typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_remove_all(Table *_Nonnull table, uint32_t key) // error: (*table->head->next)->next may point to freed memory when table_remove_all returns // error: table->head->next->next may point to freed memory when table_remove_all returns // error: table->head may point to freed memory when table_remove_all returns // error: table->head->next may point to freed memory when table_remove_all returns
{
    Entry *prev = nullptr;
    Entry *entry = table->head;
    while (entry != nullptr) {
        Entry *next = entry->next; // error: entry may point to freed memory where it's dereferenced
        if (entry->key == key) { // error: entry may point to freed memory where it's dereferenced
            if (prev == nullptr) {
                table->head = next; // error: next may point to freed memory where it's stored in table->head
            } else {
                prev->next = next; // error: prev may point to freed memory where it's dereferenced // error: next may point to freed memory where it's stored in prev->next
            }
            free(entry); // error: entry may point to freed memory where it's argument 1 of free
        }
        prev = entry;
        entry = next;
    }
}
