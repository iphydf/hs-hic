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

void table_clear(Table *_Nonnull table) // error: table->head->next->next may point to freed memory when table_clear returns // error: (*table->head->next)->next may point to freed memory when table_clear returns // error: table->head->next may point to freed memory when table_clear returns
{
    Entry *entry = table->head;
    while (entry != nullptr) {
        free(entry); // error: entry may point to freed memory where it's argument 1 of free
        entry = entry->next; // error: entry may point to freed memory where it's dereferenced
    }
    table->head = nullptr;
}
