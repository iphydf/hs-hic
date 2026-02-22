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

bool table_remove(Table *_Nonnull table, uint32_t key)
{
    Entry *prev = nullptr;
    Entry *entry = table->head;
    while (entry != nullptr) {
        if (entry->key == key) {
            if (prev == nullptr) {
                table->head = entry->next;
            } else {
                prev->next = entry->next;
            }
            free(entry->data);
            free(entry);
            return true;
        }
        prev = entry;
        entry = entry->next;
    }
    return false;
}

void table_remove_all(Table *_Nonnull table, uint32_t key)
{
    Entry *prev = nullptr;
    Entry *entry = table->head;
    while (entry != nullptr) {
        Entry *next = entry->next;
        if (entry->key == key) {
            if (prev == nullptr) {
                table->head = next;
            } else {
                prev->next = next;
            }
            free(entry->data);
            free(entry);
        } else {
            prev = entry;
        }
        entry = next;
    }
}

void table_remove_through_link(Table *_Nonnull table, uint32_t key)
{
    Entry **link = &table->head;
    while (*link != nullptr) {
        Entry *entry = *link;
        if (entry->key == key) {
            *link = entry->next;
            free(entry->data);
            free(entry);
            return;
        }
        link = &entry->next;
    }
}
